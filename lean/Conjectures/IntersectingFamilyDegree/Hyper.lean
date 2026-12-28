import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Central
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Conjectures.IntersectingFamilyDegree.Slice

/-!
# A fourth moment bound for harmonic polynomials on a nearly balanced slice

For a homogeneous harmonic polynomial of degree `d`, the fourth moment on the `k`-subsets of a
`(2k+m)`-set is at most a constant times the square of the second moment, with a constant that
depends on `d` and a bound for `m`. The proof transfers the Bonami lemma from the discrete cube:
the moments on the layers of the cube are polynomials in the size of the layer.
-/

open Finset

namespace IntersectingFamilyDegree

variable {α : Type*} [DecidableEq α]

/-- The multilinear polynomial with coefficients `c` on the subsets of `s`. -/
def poly (s : Finset α) (c : Finset α → ℝ) (K : Finset α) : ℝ :=
  ∑ S ∈ s.powerset, if S ⊆ K then c S else 0

lemma sum_powerset_insert' {s : Finset α} {a : α} (ha : a ∉ s) (g : Finset α → ℝ) :
    ∑ K ∈ (insert a s).powerset, g K = ∑ K ∈ s.powerset, (g K + g (insert a K)) := by
  rw [sum_powerset_insert ha, sum_add_distrib]

/-- The Bonami lemma on the cube of subsets of `s`, in the uncentred monomials. -/
theorem bonami (s : Finset α) (d : ℕ) (c : Finset α → ℝ) (hc : ∀ S ⊆ s, d < #S → c S = 0) :
    2 ^ #s * ∑ K ∈ s.powerset, poly s c K ^ 4 ≤ 9 ^ d * (∑ K ∈ s.powerset, poly s c K ^ 2) ^ 2 := by
  induction s using Finset.induction_on generalizing d c with
  | empty =>
    have h : (1 : ℝ) ≤ 9 ^ d := one_le_pow₀ (by norm_num)
    simp only [card_empty, pow_zero, one_mul, powerset_empty, sum_singleton]
    nlinarith [pow_nonneg (sq_nonneg (poly ∅ c ∅)) 2]
  | insert a s ha ih =>
    obtain ⟨g, hg⟩ : ∃ g : Finset α → ℝ, g = poly s (fun S => c S + c (insert a S) / 2) := ⟨_, rfl⟩
    obtain ⟨h, hh⟩ : ∃ h : Finset α → ℝ, h = poly s (fun S => c (insert a S) / 2) := ⟨_, rfl⟩
    have e1 : ∀ K ∈ s.powerset, poly (insert a s) c K = g K - h K := by
      intro K hK
      have haK : a ∉ K := fun hh => ha (mem_powerset.1 hK hh)
      rw [poly, sum_powerset_insert' ha, hg, hh, poly, poly, ← sum_sub_distrib]
      refine sum_congr rfl fun S _ => ?_
      have : ¬ insert a S ⊆ K := fun hh => haK (hh (mem_insert_self _ _))
      by_cases hS : S ⊆ K <;> simp [hS, this]
    have e2 : ∀ K ∈ s.powerset, poly (insert a s) c (insert a K) = g K + h K := by
      intro K hK
      rw [poly, sum_powerset_insert' ha, hg, hh, poly, poly, ← sum_add_distrib]
      refine sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun hh => ha (mem_powerset.1 hS hh)
      have i1 : S ⊆ insert a K ↔ S ⊆ K := subset_insert_iff_of_notMem haS
      have i2 : insert a S ⊆ insert a K ↔ S ⊆ K := insert_subset_insert_iff haS
      simp only [i1, i2]
      split_ifs <;> ring
    have s4 : ∑ K ∈ (insert a s).powerset, poly (insert a s) c K ^ 4
        = ∑ K ∈ s.powerset, ((g K - h K) ^ 4 + (g K + h K) ^ 4) := by
      rw [sum_powerset_insert' ha]
      exact sum_congr rfl fun K hK => by rw [e1 K hK, e2 K hK]
    have s3 : ∑ K ∈ (insert a s).powerset, poly (insert a s) c K ^ 2
        = ∑ K ∈ s.powerset, ((g K - h K) ^ 2 + (g K + h K) ^ 2) := by
      rw [sum_powerset_insert' ha]
      exact sum_congr rfl fun K hK => by rw [e1 K hK, e2 K hK]
    rw [s4, s3, card_insert_of_notMem ha]
    obtain ⟨A, hA⟩ : ∃ A, A = ∑ K ∈ s.powerset, g K ^ 4 := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = ∑ K ∈ s.powerset, h K ^ 4 := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X, X = ∑ K ∈ s.powerset, g K ^ 2 * h K ^ 2 := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = ∑ K ∈ s.powerset, g K ^ 2 := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = ∑ K ∈ s.powerset, h K ^ 2 := ⟨_, rfl⟩
    have s1 : ∑ K ∈ s.powerset, ((g K - h K) ^ 4 + (g K + h K) ^ 4) = 2 * A + 12 * X + 2 * B := by
      rw [hA, hB, hX, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun K _ => by ring
    have s2 : ∑ K ∈ s.powerset, ((g K - h K) ^ 2 + (g K + h K) ^ 2) = 2 * G + 2 * H := by
      rw [hG, hH, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun K _ => by ring
    rw [s1, s2]
    have hA0 : 0 ≤ A := by rw [hA]; exact sum_nonneg fun _ _ => by positivity
    have hB0 : 0 ≤ B := by rw [hB]; exact sum_nonneg fun _ _ => by positivity
    have hX0 : 0 ≤ X := by rw [hX]; exact sum_nonneg fun _ _ => by positivity
    have hG0 : 0 ≤ G := by rw [hG]; exact sum_nonneg fun _ _ => by positivity
    have hH0 : 0 ≤ H := by rw [hH]; exact sum_nonneg fun _ _ => by positivity
    have i1 : 2 ^ #s * A ≤ 9 ^ d * G ^ 2 := by
      rw [hA, hG, hg]
      refine ih d _ fun S hSs hS => ?_
      rw [hc S (hSs.trans (subset_insert _ _)) hS, hc _ (insert_subset_insert _ hSs)
        (hS.trans_le (card_le_card (subset_insert _ _)))]; norm_num
    have i2 : 9 * (2 ^ #s * B) ≤ 9 ^ d * H ^ 2 := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · have hz : ∀ K ∈ s.powerset, h K = 0 := by
          intro K _
          rw [hh, poly]
          refine sum_eq_zero fun S hS => ?_
          rw [hc _ (insert_subset_insert _ (mem_powerset.1 hS)) (card_pos.2 ⟨a, mem_insert_self _ _⟩)]; simp
        have : B = 0 := by rw [hB]; exact sum_eq_zero fun K hK => by rw [hz K hK]; norm_num
        rw [this, mul_zero, mul_zero]; positivity
      · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
        have : 2 ^ #s * B ≤ 9 ^ e * H ^ 2 := by
          rw [hB, hH, hh]
          refine ih e _ fun S hSs hS => ?_
          have haS : a ∉ S := fun h' => ha (hSs h')
          rw [hc _ (insert_subset_insert _ hSs) (by rw [card_insert_of_notMem haS]; omega)]
          norm_num
        rw [pow_succ]; linarith
    have i3 : 3 * (2 ^ #s * X) ≤ 9 ^ d * (G * H) := by
      have n1 : (0 : ℝ) ≤ 3 * (2 ^ #s * X) := by positivity
      have n2 : (0 : ℝ) ≤ 9 ^ d * (G * H) := by positivity
      refine (sq_le_sq₀ n1 n2).1 ?_
      have cs : X ^ 2 ≤ A * B := by
        have := sum_mul_sq_le_sq_mul_sq s.powerset (fun K => g K ^ 2) (fun K => h K ^ 2)
        simp only [← pow_mul] at this
        rwa [← hX, ← hA, ← hB] at this
      calc (3 * (2 ^ #s * X)) ^ 2 = 9 * (2 ^ #s) ^ 2 * X ^ 2 := by ring
        _ ≤ 9 * (2 ^ #s) ^ 2 * (A * B) := by gcongr
        _ = (2 ^ #s * A) * (9 * (2 ^ #s * B)) := by ring
        _ ≤ (9 ^ d * G ^ 2) * (9 ^ d * H ^ 2) := mul_le_mul i1 i2 (by positivity) (by positivity)
        _ = _ := by ring
    have hH2 : 0 ≤ (9 : ℝ) ^ d * H ^ 2 := by positivity
    calc _ = 4 * (2 ^ #s * A) + 24 * (2 ^ #s * X) + 4 * (2 ^ #s * B) := by ring
      _ ≤ 4 * (9 ^ d * G ^ 2) + 8 * (9 ^ d * (G * H)) + 4 * (9 ^ d * H ^ 2) := by linarith
      _ = _ := by ring

/-! ### Moments on layers are polynomials -/

open Polynomial in
/-- The sum of `g` over the `j`-sets is `(n choose j)` times a polynomial in `j` of degree at most
`D`. -/
def LevelPoly [Fintype α] (D : ℕ) (g : Finset α → ℝ) : Prop :=
  ∃ q : ℝ[X], q.natDegree ≤ D ∧ ∀ j ≤ Fintype.card α,
    ∑ K ∈ powersetCard j univ, g K = (Fintype.card α).choose j * q.eval (j : ℝ)

section LevelPoly

variable [Fintype α]

omit [DecidableEq α] in
lemma LevelPoly.sum {ι : Type*} {D : ℕ} (s : Finset ι) {g : ι → Finset α → ℝ}
    (h : ∀ i ∈ s, LevelPoly D (g i)) : LevelPoly D (fun K => ∑ i ∈ s, g i K) := by
  classical
  choose! q hq1 hq2 using h
  refine ⟨∑ i ∈ s, q i, Polynomial.natDegree_sum_le_of_forall_le _ _ hq1, fun j hj => ?_⟩
  rw [sum_comm, Polynomial.eval_finsetSum, mul_sum]
  exact sum_congr rfl fun i hi => hq2 i hi j hj

lemma levelPoly_mono (S : Finset α) (w : ℝ) {D : ℕ} (hD : #S ≤ D) :
    LevelPoly D (fun K => if S ⊆ K then w else 0) := by
  have hS : #S ≤ Fintype.card α := card_le_univ S
  have hpos : ((Fintype.card α).descFactorial #S : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 hS).ne'
  refine ⟨Polynomial.C (w / (Fintype.card α).descFactorial #S) * descPochhammer ℝ #S, ?_, ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]; exact hD
  · intro j hj
    rw [← sum_filter, sum_const, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C,
      descPochhammer_eval_eq_descFactorial]
    by_cases hSj : #S ≤ j
    · rw [card_supersets (subset_univ _) j hSj, card_univ]
      have h1 := Nat.choose_mul (n := Fintype.card α) hSj
      rw [div_mul_eq_mul_div, mul_div_assoc', eq_div_iff hpos]
      have h2 := Nat.descFactorial_eq_factorial_mul_choose (Fintype.card α) #S
      have h3 := Nat.descFactorial_eq_factorial_mul_choose j #S
      have h1' : ((Fintype.card α).choose j : ℝ) * j.choose #S
          = (Fintype.card α).choose #S * (Fintype.card α - #S).choose (j - #S) := by
        exact_mod_cast h1
      rw [h2, h3]; push_cast
      linear_combination (-(w * (#S).factorial)) * h1'
    · have h1 : j.descFactorial #S = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
      have h2 : (powersetCard j (univ : Finset α)).filter (fun K => S ⊆ K) = ∅ := by
        rw [filter_eq_empty_iff]
        intro K hK hSK
        have := card_le_card hSK
        rw [(mem_powersetCard.1 hK).2] at this
        omega
      rw [h1, h2]; simp

lemma levelPoly_sq {d : ℕ} (c : Finset α → ℝ) (hc : ∀ S, d < #S → c S = 0) :
    LevelPoly (2 * d) (fun K => poly univ c K ^ 2) := by
  have e : (fun K => poly univ c K ^ 2) = fun K => ∑ p ∈ univ.powerset ×ˢ univ.powerset,
      if p.1 ∪ p.2 ⊆ K then c p.1 * c p.2 else 0 := by
    funext K
    rw [sq, poly, sum_mul_sum, sum_product]
    refine sum_congr rfl fun S _ => sum_congr rfl fun R _ => ?_
    simp only [union_subset_iff]
    by_cases h1 : S ⊆ K <;> by_cases h2 : R ⊆ K <;> simp [h1, h2]
  rw [e]
  refine LevelPoly.sum _ fun p _ => ?_
  by_cases h1 : d < #p.1
  · rw [hc _ h1]
    simpa using levelPoly_mono (∅ : Finset α) 0 (D := 2 * d) (by simp)
  by_cases h2 : d < #p.2
  · rw [hc _ h2]
    simpa using levelPoly_mono (∅ : Finset α) 0 (D := 2 * d) (by simp)
  exact levelPoly_mono _ _ ((card_union_le _ _).trans (by omega))

lemma levelPoly_four {d : ℕ} (c : Finset α → ℝ) (hc : ∀ S, d < #S → c S = 0) :
    LevelPoly (4 * d) (fun K => poly univ c K ^ 4) := by
  have e : (fun K => poly univ c K ^ 4) = fun K =>
      ∑ p ∈ (univ.powerset ×ˢ univ.powerset) ×ˢ (univ.powerset ×ˢ univ.powerset),
      if (p.1.1 ∪ p.1.2) ∪ (p.2.1 ∪ p.2.2) ⊆ K then (c p.1.1 * c p.1.2) * (c p.2.1 * c p.2.2)
        else 0 := by
    funext K
    rw [show poly univ c K ^ 4 = (poly univ c K * poly univ c K) * (poly univ c K * poly univ c K)
      by ring, sum_product, poly, sum_mul_sum, ← sum_product', sum_mul_sum]
    refine sum_congr rfl fun S _ => sum_congr rfl fun R _ => ?_
    simp only [union_subset_iff]
    by_cases h1 : S.1 ⊆ K <;> by_cases h2 : S.2 ⊆ K <;> by_cases h3 : R.1 ⊆ K <;>
      by_cases h4 : R.2 ⊆ K <;> simp [h1, h2, h3, h4]
  rw [e]
  refine LevelPoly.sum _ fun p _ => ?_
  have hz : LevelPoly (α := α) (4 * d) (fun _ => (0 : ℝ)) := by
    simpa using levelPoly_mono (∅ : Finset α) 0 (D := 4 * d) (by simp)
  by_cases h1 : d < #p.1.1
  · simpa [hc _ h1] using hz
  by_cases h2 : d < #p.1.2
  · simpa [hc _ h2] using hz
  by_cases h3 : d < #p.2.1
  · simpa [hc _ h3] using hz
  by_cases h4 : d < #p.2.2
  · simpa [hc _ h4] using hz
  refine levelPoly_mono _ _ ((card_union_le _ _).trans ?_)
  have := card_union_le p.1.1 p.1.2
  have := card_union_le p.2.1 p.2.2
  omega

end LevelPoly

/-! ### From the cube to one layer -/

/-- `4^k ≤ 2√k (2k choose k)`, squared. -/
lemma centralBinom_sq (k : ℕ) (hk : 1 ≤ k) : 16 ^ k ≤ 4 * k * k.centralBinom ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => simp [Nat.centralBinom, Nat.choose]
  | succ k hk ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    -- `(k+1) c' = 2 (2k+1) c`
    have h2 : ((k + 1) * (k + 1).centralBinom) ^ 2 = (2 * (2 * k + 1) * k.centralBinom) ^ 2 := by
      rw [h]
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < k + 1)
    calc (k + 1) * 16 ^ (k + 1) = 16 * (k + 1) * 16 ^ k := by ring
      _ ≤ 16 * (k + 1) * (4 * k * k.centralBinom ^ 2) := Nat.mul_le_mul_left _ ih
      _ = (16 * (k * (k + 1))) * (4 * k.centralBinom ^ 2) := by ring
      _ ≤ (4 * (2 * k + 1) ^ 2) * (4 * k.centralBinom ^ 2) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = 4 * (2 * (2 * k + 1) * k.centralBinom) ^ 2 := by ring
      _ = 4 * ((k + 1) * (k + 1).centralBinom) ^ 2 := by rw [h2]
      _ = _ := by ring

/-- Close to the middle the binomial coefficients drop by at most a factor two. -/
lemma choose_near_middle (k i : ℕ) (hi : 4 * i ^ 2 ≤ k) :
    ((2 * k).choose k : ℝ) ≤ 2 * (2 * k).choose (k + i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [add_zero]
    have : (0 : ℝ) ≤ (2 * k).choose k := Nat.cast_nonneg _
    linarith
  have hk0 : 0 < k := by nlinarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hiR : 4 * (i : ℝ) ^ 2 ≤ k := by exact_mod_cast hi
  have hik : i ≤ k := by nlinarith
  have step : ∀ l ≤ i, ((2 * k).choose k : ℝ) * (1 - 2 * i / k) ^ l ≤ (2 * k).choose (k + l) := by
    intro l hl
    induction l with
    | zero => simp
    | succ l ih =>
      have h1 := ih (by omega)
      have h2 := Nat.choose_succ_right_eq (2 * k) (k + l)
      rw [show 2 * k - (k + l) = k - l by omega] at h2
      have h3 : ((2 * k).choose (k + l + 1) : ℝ) * (k + l + 1) = (2 * k).choose (k + l) * (k - l) := by
        rw [← Nat.cast_sub (by omega)]; exact_mod_cast h2
      have hlR : (l : ℝ) + 1 ≤ i := by exact_mod_cast hl
      have h4 : (1 - 2 * i / k : ℝ) * (k + l + 1) ≤ k - l := by
        have : (2 * i / k : ℝ) * (k + l + 1) ≥ 2 * i := by
          rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hkR]
          exact mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l)])
            (by positivity)
        linarith
      have h0 : (0 : ℝ) ≤ 1 - 2 * i / k := by
        rw [sub_nonneg, div_le_one hkR]
        have : (1 : ℝ) ≤ i := by exact_mod_cast hi0
        nlinarith
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < k + l + 1)
      rw [← add_assoc, h3, pow_succ]
      calc ((2 * k).choose k : ℝ) * ((1 - 2 * i / k) ^ l * (1 - 2 * i / k)) * (k + l + 1)
          = (((2 * k).choose k : ℝ) * (1 - 2 * i / k) ^ l) * ((1 - 2 * i / k) * (k + l + 1)) := by
            ring
        _ ≤ ((2 * k).choose (k + l) : ℝ) * ((1 - 2 * i / k) * (k + l + 1)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
  have h1 := step i le_rfl
  have h2 : (1 / 2 : ℝ) ≤ (1 - 2 * i / k) ^ i := by
    have b := one_add_mul_le_pow (a := (-(2 * i / k) : ℝ)) (by
      have : (2 * i / k : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hkR]
        have : (i : ℝ) ≤ k := by exact_mod_cast hik
        linarith
      linarith) i
    have e : (i : ℝ) * (2 * i / k) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hkR]; nlinarith
    rw [← sub_eq_add_neg] at b
    linarith
  have h3 : ((2 * k).choose k : ℝ) * (1 / 2) ≤ (2 * k).choose k * (1 - 2 * i / k) ^ i :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  linarith

open Polynomial in
/-- A polynomial of degree at most `D` that is nonnegative on `{0, …, n}` takes at `k` a value at
most a constant times its mean over the binomial distribution. -/
lemma eval_le_mean (D m k : ℕ) (hk : 4 * (D + 1) ^ 2 ≤ k) (q : ℝ[X]) (hq : q.natDegree ≤ D)
    (h0 : ∀ j ≤ 2 * k + m, 0 ≤ q.eval (j : ℝ)) :
    2 ^ (2 * k + m) * q.eval (k : ℝ) ≤ (2 ^ (D + 1) * (D + 1) * (16 * (D + 1) * 2 ^ m))
      * ∑ j ∈ range (2 * k + m + 1), (2 * k + m).choose j * q.eval (j : ℝ) := by
  obtain ⟨d, hd⟩ : ∃ d, d = D + 1 := ⟨_, rfl⟩
  rw [← hd] at hk
  have hd1 : 1 ≤ d := by omega
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.sqrt (k / (4 * d ^ 2)) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL, Nat.le_sqrt, Nat.le_div_iff_mul_le (by positivity)]; omega
  have hLu : 4 * (d * L) ^ 2 ≤ k := by
    have h1 := Nat.sqrt_le' (k / (4 * d ^ 2))
    rw [← hL, Nat.le_div_iff_mul_le (by positivity)] at h1
    calc _ = L ^ 2 * (4 * d ^ 2) := by ring
      _ ≤ k := h1
  have hLl : k ≤ 16 * (d * L) ^ 2 := by
    have h1 := Nat.lt_succ_sqrt' (k / (4 * d ^ 2))
    rw [← hL, Nat.succ_eq_add_one, Nat.div_lt_iff_lt_mul (by positivity)] at h1
    have h2 : (L + 1) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc k ≤ (L + 1) ^ 2 * (4 * d ^ 2) := h1.le
      _ ≤ (2 * L) ^ 2 * (4 * d ^ 2) := Nat.mul_le_mul_right _ h2
      _ = _ := by ring
  have hdL : d * L ≤ k := by nlinarith
  -- the weights near `k`
  have hw : ∀ i ≤ d * L, (2 : ℝ) ^ (2 * k + m) ≤ 16 * d * 2 ^ m * L * (2 * k + m).choose (k + i) := by
    intro i hi
    have h1 := centralBinom_sq k (by nlinarith)
    have h2 : (4 : ℝ) ^ k ≤ 8 * (d * L) * (2 * k).choose k := by
      have h3 : (4 ^ k) ^ 2 ≤ (8 * (d * L) * k.centralBinom) ^ 2 := by
        calc (4 ^ k) ^ 2 = 16 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          _ ≤ 4 * k * k.centralBinom ^ 2 := h1
          _ ≤ 4 * (16 * (d * L) ^ 2) * k.centralBinom ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLl)
          _ = _ := by ring
      have h4 := (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).1 h3
      rw [Nat.centralBinom_eq_two_mul_choose] at h4
      exact_mod_cast h4
    have h3 := choose_near_middle k i ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hi 2)).trans hLu)
    have h4 : ((2 * k).choose (k + i) : ℝ) ≤ (2 * k + m).choose (k + i) := by
      exact_mod_cast Nat.choose_le_choose _ (by omega)
    calc (2 : ℝ) ^ (2 * k + m) = 2 ^ m * 4 ^ k := by
          rw [pow_add, pow_mul]; norm_num; ring
      _ ≤ 2 ^ m * (8 * (d * L) * (2 * (2 * k + m).choose (k + i))) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = _ := by ring
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ j ∈ range (2 * k + m + 1),
    ((2 * k + m).choose j : ℝ) * q.eval (j : ℝ) := ⟨_, rfl⟩
  rw [← hM]
  -- finite differences
  have hdiff : ∀ h : ℕ, 1 ≤ h → h ≤ L →
      q.eval (k : ℝ) ≤ ∑ r ∈ range d, 2 ^ d * q.eval ((k + (r + 1) * h : ℕ) : ℝ) := by
    intro h hh1 hhL
    obtain ⟨P, hP⟩ : ∃ P : ℝ[X], P = q.comp (C (h : ℝ) * X + C (k : ℝ)) := ⟨_, rfl⟩
    have hPd : P.natDegree < d := by
      rw [hP]
      refine lt_of_le_of_lt (natDegree_comp_le.trans (Nat.mul_le_mul_left _ natDegree_linear_le)) ?_
      omega
    have hPe : ∀ r : ℕ, P.eval (0 + r • (1 : ℝ)) = q.eval ((k + r * h : ℕ) : ℝ) := by
      intro r
      rw [hP]
      simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, nsmul_eq_mul, mul_one, zero_add]
      congr 1; push_cast; ring
    have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hPd) 0
    rw [fwdDiff_iter_eq_sum_shift, sum_range_succ'] at hz
    simp only [hPe] at hz
    simp only [Pi.zero_apply, zero_mul, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.sub_zero, zsmul_eq_mul] at hz
    push_cast at hz
    have e0 : |q.eval (k : ℝ)| = |∑ r ∈ range d, (-1 : ℝ) ^ (d - (r + 1)) * d.choose (r + 1)
        * q.eval ((k + (r + 1) * h : ℕ) : ℝ)| := by
      have : (-1 : ℝ) ^ d * q.eval (k : ℝ) = - ∑ r ∈ range d, (-1 : ℝ) ^ (d - (r + 1))
          * d.choose (r + 1) * q.eval ((k + (r + 1) * h : ℕ) : ℝ) := by
        push_cast; linarith
      rw [← abs_neg (∑ r ∈ range d, _), ← this, abs_mul]; simp
    refine (le_abs_self _).trans ?_
    rw [e0]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
    have hr' : r + 1 ≤ d := mem_range.1 hr
    have hpt : 0 ≤ q.eval ((k + (r + 1) * h : ℕ) : ℝ) := by
      refine h0 _ ?_
      have : (r + 1) * h ≤ d * L := Nat.mul_le_mul hr' hhL
      omega
    rw [abs_mul, abs_mul, abs_of_nonneg hpt]
    refine mul_le_mul_of_nonneg_right ?_ hpt
    have : (d.choose (r + 1) : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.choose_le_two_pow d (r + 1)
    simpa using this
  have hterm0 : ∀ j ∈ range (2 * k + m + 1), 0 ≤ ((2 * k + m).choose j : ℝ) * q.eval (j : ℝ) :=
    fun j hj => mul_nonneg (Nat.cast_nonneg _) (h0 j (by have := mem_range.1 hj; omega))
  have hr : ∀ r ∈ range d, 2 ^ (2 * k + m) * ∑ h ∈ Icc 1 L, q.eval ((k + (r + 1) * h : ℕ) : ℝ)
      ≤ (16 * d * 2 ^ m * L) * M := by
    intro r hr
    have hr' : r + 1 ≤ d := mem_range.1 hr
    have hin : ∀ h ∈ Icc 1 L, (r + 1) * h ≤ d * L := fun h hh =>
      Nat.mul_le_mul hr' (mem_Icc.1 hh).2
    calc 2 ^ (2 * k + m) * ∑ h ∈ Icc 1 L, q.eval ((k + (r + 1) * h : ℕ) : ℝ)
        ≤ ∑ h ∈ Icc 1 L, (16 * d * 2 ^ m * L) * ((2 * k + m).choose (k + (r + 1) * h)
            * q.eval ((k + (r + 1) * h : ℕ) : ℝ)) := by
          rw [mul_sum]
          refine sum_le_sum fun h hh => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hw _ (hin h hh))
            (h0 _ (by have := hin h hh; omega))
      _ = (16 * d * 2 ^ m * L) * ∑ j ∈ (Icc 1 L).image (fun h => k + (r + 1) * h),
            ((2 * k + m).choose j : ℝ) * q.eval (j : ℝ) := by
          rw [← mul_sum, sum_image]
          intro x _ y _ hxy
          have : (r + 1) * x = (r + 1) * y := Nat.add_left_cancel hxy
          exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) this
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hM]
          refine sum_le_sum_of_subset_of_nonneg ?_ fun j hj _ => hterm0 j hj
          intro j hj
          obtain ⟨h, hh, rfl⟩ := mem_image.1 hj
          have := hin h hh
          rw [mem_range]; omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL1
  refine le_of_mul_le_mul_left ?_ hLR
  have hsum : (L : ℝ) * q.eval (k : ℝ)
      ≤ ∑ r ∈ range d, 2 ^ d * ∑ h ∈ Icc 1 L, q.eval ((k + (r + 1) * h : ℕ) : ℝ) := by
    have h1 : ∑ _h ∈ Icc 1 L, q.eval (k : ℝ)
        ≤ ∑ h ∈ Icc 1 L, ∑ r ∈ range d, 2 ^ d * q.eval ((k + (r + 1) * h : ℕ) : ℝ) :=
      sum_le_sum fun h hh => hdiff h (mem_Icc.1 hh).1 (mem_Icc.1 hh).2
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, sum_comm] at h1
    simpa only [mul_sum] using h1
  calc (L : ℝ) * (2 ^ (2 * k + m) * q.eval (k : ℝ))
      = 2 ^ (2 * k + m) * (L * q.eval (k : ℝ)) := by ring
    _ ≤ 2 ^ (2 * k + m) * ∑ r ∈ range d, 2 ^ d * ∑ h ∈ Icc 1 L,
          q.eval ((k + (r + 1) * h : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ∑ r ∈ range d, 2 ^ d * (2 ^ (2 * k + m) * ∑ h ∈ Icc 1 L,
          q.eval ((k + (r + 1) * h : ℕ) : ℝ)) := by
        rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
    _ ≤ ∑ r ∈ range d, 2 ^ d * ((16 * d * 2 ^ m * L) * M) :=
        sum_le_sum fun r h => mul_le_mul_of_nonneg_left (hr r h) (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, hd]; push_cast; ring

/-! ### Harmonic coefficients -/

/-- The coefficients of a homogeneous harmonic polynomial of degree `d`. -/
structure Harmonic [Fintype α] (d : ℕ) (c : Finset α → ℝ) : Prop where
  supp : ∀ S, #S ≠ d → c S = 0
  sum_eq_zero : ∀ e : Finset α, #e < d → ∑ S, (if e ⊆ S then c S else 0) = 0

section Harmonic

variable [Fintype α]

lemma poly_univ (c : Finset α → ℝ) (K : Finset α) :
    poly univ c K = ∑ S, if S ⊆ K then c S else 0 := by
  rw [poly, powerset_univ]

lemma Harmonic.poly_small {d : ℕ} {c : Finset α → ℝ} (h : Harmonic d c) {K : Finset α}
    (hK : #K < d) : poly univ c K = 0 := by
  rw [poly_univ]
  refine Finset.sum_eq_zero fun S _ => ?_
  split_ifs with hS
  · exact h.supp S (by have := card_le_card hS; omega)
  · rfl

lemma Harmonic.poly_large {d : ℕ} {c : Finset α → ℝ} (h : Harmonic d c) {K : Finset α}
    (hK : #(univ \ K) < d) : poly univ c K = 0 := by
  have e : ∀ S : Finset α, (if S ⊆ K then c S else 0)
      = ∑ R ∈ (univ \ K).powerset, (-1 : ℝ) ^ #R * (if R ⊆ S then c S else 0) := by
    intro S
    have e2 := sum_powerset_neg_one_pow_card (x := S ∩ (univ \ K))
    have e3 : (∑ R ∈ (S ∩ (univ \ K)).powerset, (-1 : ℝ) ^ #R)
        = if S ∩ (univ \ K) = ∅ then 1 else 0 := by
      have : (∑ R ∈ (S ∩ (univ \ K)).powerset, (-1 : ℝ) ^ #R)
        = ((∑ R ∈ (S ∩ (univ \ K)).powerset, (-1 : ℤ) ^ #R : ℤ) : ℝ) := by push_cast; rfl
      rw [this, e2]; push_cast; rfl
    have e4 : (S ∩ (univ \ K) = ∅) ↔ S ⊆ K := by
      rw [← disjoint_iff_inter_eq_empty, disjoint_sdiff_iff_le (subset_univ S) (subset_univ K)]
    have e5 : ∑ R ∈ (univ \ K).powerset, (-1 : ℝ) ^ #R * (if R ⊆ S then c S else 0)
        = (∑ R ∈ (S ∩ (univ \ K)).powerset, (-1 : ℝ) ^ #R) * c S := by
      simp only [mul_ite, mul_zero]
      rw [← sum_filter, sum_mul]
      refine sum_congr ?_ fun _ _ => rfl
      ext R; simp only [mem_filter, mem_powerset, subset_inter_iff]; tauto
    rw [e5, e3]
    simp only [e4]
    split_ifs <;> ring
  rw [poly_univ, sum_congr rfl fun S _ => e S, sum_comm]
  refine Finset.sum_eq_zero fun R hR => ?_
  rw [← mul_sum, h.sum_eq_zero R (by have := card_le_card (mem_powerset.1 hR); omega), mul_zero]

/-- The second moment of a harmonic polynomial on any layer is at most a constant times that on a
nearly middle layer. -/
lemma Harmonic.second_moment {d : ℕ} {c : Finset α → ℝ} (h : Harmonic d c) {q : Polynomial ℝ}
    (hq : q.natDegree ≤ 2 * d) (hqe : ∀ j ≤ Fintype.card α, ∑ K ∈ powersetCard j univ,
      poly univ c K ^ 2 = (Fintype.card α).choose j * q.eval (j : ℝ)) {k m : ℕ}
    (hn : Fintype.card α = 2 * k + m) (hm : m ≤ 2 * k) (hk : 2 * d + 1 ≤ k) {j : ℕ}
    (hj : j ≤ Fintype.card α) : q.eval (j : ℝ) ≤ 16 ^ d * q.eval (k : ℝ) := by
  have hz : ∀ i ≤ Fintype.card α, (∀ K ∈ powersetCard i (univ : Finset α), poly univ c K = 0) →
      q.eval (i : ℝ) = 0 := by
    intro i hi hK
    have h1 := hqe i hi
    rw [Finset.sum_eq_zero (fun K hK' => by rw [hK K hK']; norm_num)] at h1
    have h2 : ((Fintype.card α).choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  have hlow : ∀ i < d, q.eval (i : ℝ) = 0 := fun i hi =>
    hz i (by omega) fun K hK => h.poly_small (by rw [(mem_powersetCard.1 hK).2]; exact hi)
  have hhigh : ∀ i < d, q.eval ((Fintype.card α - i : ℕ) : ℝ) = 0 := fun i hi =>
    hz _ (by omega) fun K hK => h.poly_large (by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, (mem_powersetCard.1 hK).2]; omega)
  have hnonneg : ∀ i ≤ Fintype.card α, 0 ≤ q.eval (i : ℝ) := by
    intro i hi
    have h1 : 0 ≤ ∑ K ∈ powersetCard i (univ : Finset α), poly univ c K ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    rw [hqe i hi] at h1
    exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast Nat.choose_pos hi)
  have hk0 := hnonneg k (by omega)
  by_cases hj1 : j < d
  · rw [hlow j hj1]; positivity
  by_cases hj2 : Fintype.card α < j + d
  · have := hhigh (Fintype.card α - j) (by omega)
    rw [show Fintype.card α - (Fintype.card α - j) = j by omega] at this
    rw [this]; positivity
  push Not at hj1 hj2
  -- the polynomial with the known roots
  obtain ⟨R, hR⟩ : ∃ R : Polynomial ℝ, R = ∏ i ∈ range d,
    ((Polynomial.X - Polynomial.C (i : ℝ))
      * (Polynomial.C ((Fintype.card α - i : ℕ) : ℝ) - Polynomial.X)) := ⟨_, rfl⟩
  have hRe : ∀ x : ℝ, R.eval x
      = ∏ i ∈ range d, ((x - i) * (((Fintype.card α - i : ℕ) : ℝ) - x)) := by
    intro x; rw [hR, Polynomial.eval_prod]; simp
  have hRd : R.natDegree ≤ 2 * d := by
    rw [hR]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc _ ≤ ∑ i ∈ range d, 2 := by
          refine sum_le_sum fun i _ => Polynomial.natDegree_mul_le.trans ?_
          have h1 := Polynomial.natDegree_X_sub_C_le (i : ℝ)
          have h2 : (Polynomial.C ((Fintype.card α - i : ℕ) : ℝ) - Polynomial.X).natDegree ≤ 1 := by
            refine (Polynomial.natDegree_sub_le _ _).trans ?_
            simp
          omega
      _ = _ := by simp [mul_comm]
  have hRlow : ∀ i < d, R.eval (i : ℝ) = 0 := fun i hi => by
    rw [hRe]; exact prod_eq_zero (mem_range.2 hi) (by simp)
  have hRhigh : ∀ i < d, R.eval ((Fintype.card α - i : ℕ) : ℝ) = 0 := fun i hi => by
    rw [hRe]; exact prod_eq_zero (mem_range.2 hi) (by simp)
  have hzero : Polynomial.C (R.eval (k : ℝ)) * q - Polynomial.C (q.eval (k : ℝ)) * R = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      (((range d ∪ (range d).image (fun i => Fintype.card α - i)) ∪ {k}).map Nat.castEmbedding) ?_ ?_
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
      simp only [mem_union, mem_range, mem_image, mem_singleton] at hi
      simp only [Nat.castEmbedding_apply, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C]
      rcases hi with (hi | ⟨i, hi, rfl⟩) | rfl
      · rw [hlow i hi, hRlow i hi]; ring
      · rw [hhigh i hi, hRhigh i hi]; ring
      · ring
    · have hcard : #((range d ∪ (range d).image (fun i => Fintype.card α - i)) ∪ {k}) = 2 * d + 1 := by
        rw [card_union_of_disjoint, card_union_of_disjoint, card_image_of_injOn, card_range,
          card_singleton]
        · ring
        · intro x hx y hy hxy
          rw [coe_range, Set.mem_Iio] at hx hy
          simp only at hxy
          omega
        · rw [disjoint_left]
          intro x hx hx'
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hx'
          rw [mem_range] at hx hi
          omega
        · rw [disjoint_singleton_right]
          simp only [mem_union, mem_range, mem_image, not_or, not_exists, not_and]
          exact ⟨by omega, fun i hi => by omega⟩
      rw [card_map, hcard]
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
      have h1 := (Polynomial.natDegree_C_mul_le (R.eval (k : ℝ)) q).trans hq
      have h2 := (Polynomial.natDegree_C_mul_le (q.eval (k : ℝ)) R).trans hRd
      omega
  have hprop : R.eval (k : ℝ) * q.eval (j : ℝ) = q.eval (k : ℝ) * R.eval (j : ℝ) := by
    have := congrArg (Polynomial.eval (j : ℝ)) hzero
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero] at this
    linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hRk : ((k : ℝ) ^ 2 / 4) ^ d ≤ R.eval (k : ℝ) := by
    rw [hRe, ← card_range d, ← prod_const, card_range]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
    have hi' := mem_range.1 hi
    have h1 : (k : ℝ) / 2 ≤ k - i := by
      have : ((2 * i : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * i ≤ k)
      push_cast at this; linarith
    have h2 : (k : ℝ) / 2 ≤ ((Fintype.card α - i : ℕ) : ℝ) - k := by
      have : ((k + k : ℕ) : ℝ) ≤ ((Fintype.card α - i + i : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + k ≤ Fintype.card α - i + i)
      push_cast at this; linarith
    calc (k : ℝ) ^ 2 / 4 = (k / 2) * (k / 2) := by ring
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by linarith)
  have hRj : R.eval (j : ℝ) ≤ (4 * (k : ℝ) ^ 2) ^ d := by
    rw [hRe, ← card_range d, ← prod_const, card_range]
    have hb : ∀ i ∈ range d, (0 : ℝ) ≤ (j : ℝ) - i ∧ (0 : ℝ) ≤ ((Fintype.card α - i : ℕ) : ℝ) - j ∧
        ((j : ℝ) - i) + (((Fintype.card α - i : ℕ) : ℝ) - j) ≤ 4 * k := by
      intro i hi
      have hi' := mem_range.1 hi
      have e1 : (i : ℝ) ≤ j := by exact_mod_cast (by omega : i ≤ j)
      have e2 : (j : ℝ) ≤ ((Fintype.card α - i : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j ≤ Fintype.card α - i)
      have e3 : ((Fintype.card α - i : ℕ) : ℝ) ≤ ((4 * k + i : ℕ) : ℝ) := by
        exact_mod_cast (by omega : Fintype.card α - i ≤ 4 * k + i)
      push_cast at e3
      exact ⟨by linarith, by linarith, by linarith⟩
    refine prod_le_prod₀ (fun i hi => mul_nonneg (hb i hi).1 (hb i hi).2.1) fun i hi => ?_
    obtain ⟨b1, b2, b3⟩ := hb i hi
    nlinarith [sq_nonneg (((j : ℝ) - i) - (((Fintype.card α - i : ℕ) : ℝ) - j))]
  have hp : (0 : ℝ) < ((k : ℝ) ^ 2 / 4) ^ d := by positivity
  refine le_of_mul_le_mul_left ?_ hp
  calc ((k : ℝ) ^ 2 / 4) ^ d * q.eval (j : ℝ) ≤ R.eval (k : ℝ) * q.eval (j : ℝ) :=
        mul_le_mul_of_nonneg_right hRk (hnonneg j hj)
    _ = q.eval (k : ℝ) * R.eval (j : ℝ) := hprop
    _ ≤ q.eval (k : ℝ) * (4 * (k : ℝ) ^ 2) ^ d := mul_le_mul_of_nonneg_left hRj hk0
    _ = _ := by
        rw [show 4 * (k : ℝ) ^ 2 = (k ^ 2 / 4) * 16 by ring, mul_pow]; ring

omit [DecidableEq α] in
/-- Sums over all subsets, layer by layer. -/
lemma sum_powerset_layers (g : Finset α → ℝ) :
    ∑ K ∈ (univ : Finset α).powerset, g K
      = ∑ j ∈ range (Fintype.card α + 1), ∑ K ∈ powersetCard j univ, g K := by
  rw [sum_powerset, card_univ]

/-- The constant in the fourth moment bound. -/
def hyperConst (d m : ℕ) : ℝ :=
  2 ^ (4 * d + 1) * ((4 * d : ℕ) + 1) * (16 * ((4 * d : ℕ) + 1) * 2 ^ m) * 9 ^ d * (16 ^ d) ^ 2

lemma hyperConst_pos (d m : ℕ) : 0 < hyperConst d m := by rw [hyperConst]; positivity

/-- **Fourth moments of harmonic polynomials on a nearly balanced slice.** -/
theorem Harmonic.fourth_moment {d : ℕ} {c : Finset α → ℝ} (h : Harmonic d c) {k m : ℕ}
    (hn : Fintype.card α = 2 * k + m) (hm : m ≤ 2 * k) (hk : 4 * (4 * d + 1) ^ 2 ≤ k) :
    (Fintype.card α).choose k * ∑ K ∈ powersetCard k univ, poly univ c K ^ 4
      ≤ hyperConst d m * (∑ K ∈ powersetCard k univ, poly univ c K ^ 2) ^ 2 := by
  have hc : ∀ S, d < #S → c S = 0 := fun S hS => h.supp S hS.ne'
  obtain ⟨q₂, hd₂, he₂⟩ := levelPoly_sq c hc
  obtain ⟨q₄, hd₄, he₄⟩ := levelPoly_four c hc
  have hkn : k ≤ Fintype.card α := by omega
  have hN : (0 : ℝ) < (Fintype.card α).choose k := by exact_mod_cast Nat.choose_pos hkn
  have hdk : 2 * d + 1 ≤ k := by nlinarith
  have hq4 : ∀ j ≤ 2 * k + m, 0 ≤ q₄.eval (j : ℝ) := by
    intro j hj
    have h1 : 0 ≤ ∑ K ∈ powersetCard j (univ : Finset α), poly univ c K ^ 4 :=
      sum_nonneg fun _ _ => by positivity
    rw [he₄ j (by omega)] at h1
    exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast Nat.choose_pos (by omega))
  have hq2 : 0 ≤ q₂.eval (k : ℝ) := by
    have h1 : 0 ≤ ∑ K ∈ powersetCard k (univ : Finset α), poly univ c K ^ 2 :=
      sum_nonneg fun _ _ => by positivity
    rw [he₂ k hkn] at h1
    exact nonneg_of_mul_nonneg_right h1 hN
  have b1 := eval_le_mean (4 * d) m k hk q₄ hd₄ hq4
  have b2 := bonami univ d c fun S _ => hc S
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ K ∈ (univ : Finset α).powerset, poly univ c K ^ 2 := ⟨_, rfl⟩
  have b3 : Z ≤ 2 ^ (2 * k + m) * (16 ^ d * q₂.eval (k : ℝ)) := by
    rw [hZ, sum_powerset_layers]
    calc _ = ∑ j ∈ range (Fintype.card α + 1), ((Fintype.card α).choose j : ℝ) * q₂.eval (j : ℝ) :=
          sum_congr rfl fun j hj => he₂ j (by have := mem_range.1 hj; omega)
      _ ≤ ∑ j ∈ range (Fintype.card α + 1),
            ((Fintype.card α).choose j : ℝ) * (16 ^ d * q₂.eval (k : ℝ)) :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (h.second_moment hd₂ he₂ hn hm hdk (by have := mem_range.1 hj; omega))
            (Nat.cast_nonneg _)
      _ = _ := by
          rw [← sum_mul, ← hn]
          congr 1
          exact_mod_cast Nat.sum_range_choose _
  have hZ0 : 0 ≤ Z := by rw [hZ]; exact sum_nonneg fun _ _ => by positivity
  rw [← hZ, sum_powerset_layers, sum_congr rfl fun j hj =>
    he₄ j (by have := mem_range.1 hj; omega), card_univ, hn] at b2
  rw [he₄ k hkn, he₂ k hkn, hn]
  rw [hn] at hN
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ j ∈ range (2 * k + m + 1),
    ((2 * k + m).choose j : ℝ) * q₄.eval (j : ℝ) := ⟨_, rfl⟩
  rw [← hM] at b1 b2
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ (2 * k + m) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  rw [← hP] at b1 b2 b3
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 ^ (4 * d + 1) * ((4 * d : ℕ) + 1)
    * (16 * ((4 * d : ℕ) + 1) * 2 ^ m) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hcB : hyperConst d m = B * 9 ^ d * (16 ^ d) ^ 2 := by rw [hyperConst, hB]
  rw [← hB] at b1
  have b4 : q₄.eval (k : ℝ) ≤ hyperConst d m * q₂.eval (k : ℝ) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < P ^ 2)
    calc P ^ 2 * q₄.eval (k : ℝ) = P * (P * q₄.eval (k : ℝ)) := by ring
      _ ≤ P * (B * M) := mul_le_mul_of_nonneg_left b1 hP0.le
      _ = B * (P * M) := by ring
      _ ≤ B * (9 ^ d * Z ^ 2) := mul_le_mul_of_nonneg_left b2 hB0
      _ ≤ B * (9 ^ d * (P * (16 ^ d * q₂.eval (k : ℝ))) ^ 2) := by gcongr
      _ = _ := by rw [hcB]; ring
  calc _ = ((2 * k + m).choose k : ℝ) ^ 2 * q₄.eval (k : ℝ) := by ring
    _ ≤ ((2 * k + m).choose k : ℝ) ^ 2 * (hyperConst d m * q₂.eval (k : ℝ) ^ 2) := by gcongr
    _ = _ := by ring

end Harmonic

end IntersectingFamilyDegree
