import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Signed sums near multiples of the large scale

Offsets with index in `P` are uniform on `1, …, Λ`. The other offsets are `Λ` plus a number below
`q`. The signed sums over subsets of the complement of `P` therefore lie near multiples of `Λ`, and
the multiplicities are binomial coefficients. Averaging over two offsets with index in `P` makes
the number of solutions of one relation nearly constant.
-/

namespace GriffithsRestrictedSums

open Finset

/-- Binomial coefficients with an integer lower index. -/
def cz (m : ℕ) (z : ℤ) : ℝ := if 0 ≤ z then (m.choose z.toNat : ℝ) else 0

lemma cz_nat (m u : ℕ) : cz m u = m.choose u := by simp [cz]

lemma cz_le (m : ℕ) (z : ℤ) : cz m z ≤ m.choose (m / 2) := by
  unfold cz; split_ifs
  · exact_mod_cast Nat.choose_le_middle _ _
  · positivity

lemma cz_diff {m : ℕ} {Dm : ℝ} (hD : ∀ z : ℤ, |cz m (z + 1) - cz m z| ≤ Dm) (z : ℤ) :
    ∀ k : ℤ, |cz m (z + k) - cz m z| ≤ |(k : ℝ)| * Dm := by
  have h : ∀ (n : ℕ) (z : ℤ), |cz m (z + n) - cz m z| ≤ n * Dm := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      have h1 := ih z
      have h2 := hD (z + n)
      have h3 := abs_sub_le (cz m (z + (n + 1 : ℕ))) (cz m (z + n)) (cz m z)
      push_cast at h3 ⊢
      rw [← add_assoc] at h3 ⊢
      linarith
  intro k
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using h n z
  · have := h n (z + -n)
    rw [neg_add_cancel_right, abs_sub_comm] at this
    simpa using this

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The offset at `i` as a function of a uniform choice. -/
def off (P : Finset ι) (q Λ : ℕ) (i : ι) (y : Fin Λ) : ℕ := if i ∈ P then y + 1 else Λ + y % q

/-- The sign of a term when a subset `T` is toggled. -/
def sgn (T : Finset ι) (i : ι) : ℤ := if i ∈ T then -1 else 1

/-- The change of the sum of `T` when the members of `D` are toggled. -/
def Y (P : Finset ι) (q Λ : ℕ) (T : Finset ι) (ω : ι → Fin Λ) (D : Finset ι) : ℤ :=
  ∑ i ∈ D, sgn T i * off P q Λ i (ω i)

variable {P : Finset ι} {q Λ : ℕ} {T : Finset ι}

omit [Fintype ι] in
lemma sgn_cases (T : Finset ι) (i : ι) : sgn T i = 1 ∨ sgn T i = -1 := by
  unfold sgn; split_ifs <;> simp

/-- The number of subsets of the complement of `P` with a given signed sum. -/
def A (P : Finset ι) (q Λ : ℕ) (T : Finset ι) (ω : ι → Fin Λ) (z : ℤ) : ℕ :=
  (Pᶜ.powerset.filter fun D => Y P q Λ T ω D = z).card

/-- The number of subsets of the complement of `P` with signed sum in a window. -/
def Win (P : Finset ι) (q Λ : ℕ) (T : Finset ι) (ω : ι → Fin Λ) (a : ℤ) : ℕ :=
  (Pᶜ.powerset.filter fun D => a ≤ Y P q Λ T ω D ∧ Y P q Λ T ω D < a + Λ).card

/-- The signed cardinality. -/
def lev (T D : Finset ι) : ℤ := ∑ i ∈ D, sgn T i

omit [Fintype ι] in
lemma card_lev (S T : Finset ι) (j : ℤ) :
    ((S.powerset.filter fun D => lev T D = j).card : ℝ) = cz S.card ((T ∩ S).card + j) := by
  have hl : ∀ D ∈ S.powerset, ((symmDiff D (T ∩ S)).card : ℤ) = (T ∩ S).card + lev T D := by
    intro D hD
    have hD := mem_powerset.1 hD
    have h1 : lev T D = ((D \ T).card : ℤ) - (D ∩ T).card := by
      unfold lev sgn
      rw [sum_ite, sum_const, sum_const, filter_mem_eq_inter, filter_notMem_eq_sdiff]
      simp; ring
    have h2 : (symmDiff D (T ∩ S)).card = (D \ T).card + ((T ∩ S) \ D).card := by
      rw [symmDiff_def, sup_eq_union, card_union_of_disjoint]
      · congr 2; ext i; have := @hD i; simp only [mem_sdiff, mem_inter]; tauto
      · rw [disjoint_left]; intro i; simp only [mem_sdiff]; tauto
    have h3 := card_sdiff_add_card_inter (T ∩ S) D
    have h4 : (T ∩ S) ∩ D = D ∩ T := by
      ext i; have := @hD i; simp only [mem_inter]; tauto
    rw [h4] at h3
    rw [h1, h2]
    omega
  unfold cz
  split_ifs with hj
  · congr 1
    rw [← card_powersetCard]
    refine card_nbij' (fun D => symmDiff D (T ∩ S)) (fun D => symmDiff D (T ∩ S)) ?_ ?_ ?_ ?_
    · intro D hD
      obtain ⟨hD, hj'⟩ := mem_filter.1 (mem_coe.1 hD)
      have := hl D hD
      have hD' := mem_powerset.1 hD
      refine mem_coe.2 (mem_powersetCard.2 ⟨?_, by simp only; omega⟩)
      intro i; have := @hD' i; simp only [mem_symmDiff, mem_inter]; tauto
    · intro D hD
      obtain ⟨hD, hj'⟩ := mem_powersetCard.1 (mem_coe.1 hD)
      have hs : symmDiff D (T ∩ S) ∈ S.powerset := by
        rw [mem_powerset]
        intro i; have := @hD i; simp only [mem_symmDiff, mem_inter]; tauto
      have := hl _ hs
      simp only [symmDiff_symmDiff_cancel_right] at this
      refine mem_coe.2 (mem_filter.2 ⟨hs, by simp only; omega⟩)
    · intro D _; simp
    · intro D _; simp
  · rw [filter_eq_empty_iff.2]
    · simp
    · intro D hD h
      have := hl D hD
      omega

lemma Y_split (hq : 0 < q) (ω : ι → Fin Λ) {D : Finset ι} (hD : D ⊆ Pᶜ) :
    |Y P q Λ T ω D - Λ * lev T D| ≤ (Pᶜ.card * q : ℕ) := by
  have h1 : Y P q Λ T ω D - Λ * lev T D = ∑ i ∈ D, sgn T i * ((ω i : ℕ) % q : ℕ) := by
    unfold Y lev
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have : i ∉ P := by simpa using hD hi
    simp only [off, this, ite_false]
    push_cast; ring
  rw [h1]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ i ∈ D, |sgn T i * (((ω i : ℕ) % q : ℕ) : ℤ)| ≤ q := by
    intro i _
    have h3 := Nat.mod_lt (ω i : ℕ) hq
    rcases sgn_cases T i with h | h <;> rw [h] <;> simp only [one_mul, neg_mul, abs_neg] <;>
      rw [abs_of_nonneg (by positivity)] <;> exact_mod_cast h3.le
  refine (sum_le_card_nsmul _ _ _ h2).trans ?_
  rw [nsmul_eq_mul]
  push_cast
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hD) (by positivity)

/-- The window starts too close to a multiple of the large scale. -/
def Bad (w Λ : ℕ) (a : ℤ) : Prop := (-a) % Λ < w ∨ (Λ : ℤ) ≤ (-a) % Λ + w

instance (w Λ : ℕ) (a : ℤ) : Decidable (Bad w Λ a) := by unfold Bad; infer_instance

lemma win_bound (hq : 0 < q) (hΛ : 0 < Λ) (hw : Pᶜ.card * q ≤ Λ) {Dm : ℝ}
    (hD : ∀ z : ℤ, |cz Pᶜ.card (z + 1) - cz Pᶜ.card z| ≤ Dm) (ω : ι → Fin Λ) (a : ℤ) {p : ℕ}
    (ha : |a| ≤ p * Λ) :
    |(Win P q Λ T ω a : ℝ) - Pᶜ.card.choose (T ∩ Pᶜ).card| ≤ p * Dm +
      (if Bad (Pᶜ.card * q) Λ a then 3 * (Pᶜ.card.choose (Pᶜ.card / 2) : ℝ) else 0) := by
  have hDm : 0 ≤ Dm := (abs_nonneg _).trans (hD 0)
  have hΛ' : (0 : ℤ) < Λ := by exact_mod_cast hΛ
  set b := (-a) % (Λ : ℤ)
  have hb0 : 0 ≤ b := Int.emod_nonneg _ hΛ'.ne'
  have hb1 : b < Λ := Int.emod_lt_of_pos _ hΛ'
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℤ, a = Λ * j₀ - b := by
    refine ⟨-((-a) / Λ), ?_⟩
    have := Int.mul_ediv_add_emod (-a) Λ
    simp only [b]; linarith
  set w := Pᶜ.card * q
  have hw' : (w : ℤ) ≤ Λ := by exact_mod_cast hw
  have key : ∀ D ∈ Pᶜ.powerset, ∃ f : ℤ, Y P q Λ T ω D = Λ * lev T D + f ∧ -w ≤ f ∧ f ≤ w := by
    intro D hD
    have := abs_le.1 (Y_split (T := T) hq ω (mem_powerset.1 hD))
    exact ⟨Y P q Λ T ω D - Λ * lev T D, by ring, this.1, this.2⟩
  by_cases hbad : Bad w Λ a
  · rw [ite_eq_left hbad]
    have hle : (Win P q Λ T ω a : ℝ) ≤ 3 * (Pᶜ.card.choose (Pᶜ.card / 2) : ℝ) := by
      have hsub : (Pᶜ.powerset.filter fun D => a ≤ Y P q Λ T ω D ∧ Y P q Λ T ω D < a + Λ) ⊆
          (Pᶜ.powerset.filter fun D => lev T D = j₀ - 1) ∪
          ((Pᶜ.powerset.filter fun D => lev T D = j₀) ∪
          (Pᶜ.powerset.filter fun D => lev T D = j₀ + 1)) := by
        intro D hD
        obtain ⟨hD, h1, h2⟩ := mem_filter.1 hD
        obtain ⟨f, h3, h4, h5⟩ := key D hD
        simp only [mem_union, mem_filter, hD, true_and]
        have h6 : lev T D < j₀ + 2 := by
          by_contra h; push Not at h
          nlinarith
        have h7 : j₀ - 2 < lev T D := by
          by_contra h; push Not at h
          nlinarith
        omega
      have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _))
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2
      rw [card_lev, card_lev, card_lev] at h2
      have h3 := cz_le Pᶜ.card ((T ∩ Pᶜ).card + (j₀ - 1))
      have h4 := cz_le Pᶜ.card ((T ∩ Pᶜ).card + j₀)
      have h5 := cz_le Pᶜ.card ((T ∩ Pᶜ).card + (j₀ + 1))
      unfold Win
      linarith
    have h1 : (Pᶜ.card.choose (T ∩ Pᶜ).card : ℝ) ≤ Pᶜ.card.choose (Pᶜ.card / 2) := by
      exact_mod_cast Nat.choose_le_middle _ _
    have h2 : (0 : ℝ) ≤ Win P q Λ T ω a := by positivity
    have h3 : (0 : ℝ) ≤ Pᶜ.card.choose (T ∩ Pᶜ).card := by positivity
    have h4 : 0 ≤ p * Dm := by positivity
    rw [abs_le]; constructor <;> linarith
  · rw [ite_eq_right hbad, add_zero]
    unfold Bad at hbad
    push Not at hbad
    obtain ⟨hb2, hb3⟩ := hbad
    change (w : ℤ) ≤ b at hb2
    change b + w < Λ at hb3
    have hset : (Pᶜ.powerset.filter fun D => a ≤ Y P q Λ T ω D ∧ Y P q Λ T ω D < a + Λ) =
        Pᶜ.powerset.filter fun D => lev T D = j₀ := by
      refine filter_congr fun D hD => ?_
      obtain ⟨f, h3, h4, h5⟩ := key D hD
      constructor
      · rintro ⟨h1, h2⟩
        refine le_antisymm ?_ ?_
        · by_contra h; push Not at h
          have h : j₀ + 1 ≤ lev T D := h
          nlinarith
        · by_contra h; push Not at h
          have h : lev T D + 1 ≤ j₀ := h
          nlinarith
      · intro h
        rw [h3, h, hj₀]
        constructor <;> linarith
    unfold Win
    rw [hset, card_lev]
    have h1 := cz_diff hD (T ∩ Pᶜ).card j₀
    rw [cz_nat] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hDm)
    have h2 := abs_le.1 ha
    have h3 : j₀ < p + 1 := by
      by_contra h; push Not at h
      nlinarith
    have h4 : -(p + 1 : ℤ) < j₀ := by
      by_contra h; push Not at h
      nlinarith
    have : |j₀| ≤ p := abs_le.2 ⟨by linarith, by linarith⟩
    exact_mod_cast this

/-- Few translates of a window are bad. -/
lemma card_bad (hΛ : 0 < Λ) (w : ℕ) (a : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (univ.filter fun y : Fin Λ => Bad w Λ (a - ε * ((y : ℕ) + 1 : ℤ))).card ≤ 2 * w := by
  have hΛ' : (0 : ℤ) < Λ := by exact_mod_cast hΛ
  have h1 : (univ.filter fun y : Fin Λ => Bad w Λ (a - ε * ((y : ℕ) + 1 : ℤ))).card ≤
      (Finset.Ico (0 : ℤ) w ∪ Finset.Ico (Λ - w : ℤ) Λ).card := by
    refine card_le_card_of_injOn (fun y => (-(a - ε * ((y : ℕ) + 1 : ℤ))) % Λ) ?_ ?_
    · intro y hy
      have hy := (mem_filter.1 (mem_coe.1 hy)).2
      have h0 := Int.emod_nonneg (-(a - ε * ((y : ℕ) + 1 : ℤ))) hΛ'.ne'
      have h2 := Int.emod_lt_of_pos (-(a - ε * ((y : ℕ) + 1 : ℤ))) hΛ'
      unfold Bad at hy
      simp only [mem_coe, mem_union, Finset.mem_Ico]
      rcases hy with h | h
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨by linarith, h2⟩
    · intro y _ y' _ h
      have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h)
      have hy := y.2; have hy' := y'.2
      have h3 : (Λ : ℤ) ∣ ((y : ℕ) : ℤ) - (y' : ℕ) := by
        rcases hε with rfl | rfl
        · convert hd using 1; ring
        · rw [← dvd_neg]; convert hd using 1; ring
      have h4 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; constructor <;> omega)
      exact Fin.ext (by omega)
  refine h1.trans ((card_union_le _ _).trans ?_)
  rw [Int.card_Ico, Int.card_Ico]
  omega

omit [Fintype ι] [DecidableEq ι] in
lemma sum_eq_window (S : Finset (Finset ι)) (F : Finset ι → ℤ) (z : ℤ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    ∑ y : Fin Λ, (S.filter fun D => F D = z - ε * ((y : ℕ) + 1 : ℤ)).card =
      (S.filter fun D => (if ε = 1 then z - Λ else z + 1) ≤ F D ∧
        F D < (if ε = 1 then z - Λ else z + 1) + Λ).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rcases hε with rfl | rfl
  · simp only [ite_true]
    split_ifs with h
    · have h1 : (z - F D - 1).toNat < Λ := by omega
      rw [sum_eq_single (⟨(z - F D - 1).toNat, h1⟩ : Fin Λ)]
      · rw [ite_eq_left]; simp only; omega
      · intro y _ hy
        rw [ite_eq_right]
        intro h2; apply hy; apply Fin.ext; simp only; omega
      · intro h; exact absurd (mem_univ _) h
    · refine sum_eq_zero fun y _ => ?_
      have := y.2
      rw [ite_eq_right]; omega
  · simp only [show ((-1 : ℤ) = 1) = False by norm_num, ite_false]
    split_ifs with h
    · have h1 : (F D - z - 1).toNat < Λ := by omega
      rw [sum_eq_single (⟨(F D - z - 1).toNat, h1⟩ : Fin Λ)]
      · rw [ite_eq_left]; simp only; omega
      · intro y _ hy
        rw [ite_eq_right]
        intro h2; apply hy; apply Fin.ext; simp only; omega
      · intro h; exact absurd (mem_univ _) h
    · refine sum_eq_zero fun y _ => ?_
      have := y.2
      rw [ite_eq_right]; omega

lemma A_congr {ω ω' : ι → Fin Λ} (h : ∀ i, i ∉ P → ω i = ω' i) (z : ℤ) :
    A P q Λ T ω z = A P q Λ T ω' z := by
  unfold A
  congr 1
  refine filter_congr fun D hD => ?_
  have : Y P q Λ T ω D = Y P q Λ T ω' D := by
    unfold Y
    refine sum_congr rfl fun i hi => ?_
    rw [h i (by simpa using mem_powerset.1 hD hi)]
  rw [this]

/-- Averaging one relation over two offsets with index in `P`. -/
lemma two_step (hq : 0 < q) (hΛ : 0 < Λ) (hw : Pᶜ.card * q ≤ Λ) {Dm : ℝ}
    (hD : ∀ z : ℤ, |cz Pᶜ.card (z + 1) - cz Pᶜ.card z| ≤ Dm) (ω : ι → Fin Λ)
    {U : Finset ι} (hU : U ⊆ P) {i i' : ι} (hii : i ≠ i') (hi : i ∈ U) (hi' : i' ∈ U) :
    |∑ y' : Fin Λ, ∑ y : Fin Λ,
      (A P q Λ T (Function.update (Function.update ω i y) i' y')
        (-Y P q Λ T (Function.update (Function.update ω i y) i' y') U) : ℝ) -
      Λ * Pᶜ.card.choose (T ∩ Pᶜ).card| ≤
      Λ * (P.card * Dm) + 2 * (Pᶜ.card * q : ℕ) *
        (3 * (Pᶜ.card.choose (Pᶜ.card / 2) : ℝ)) := by
  set rest : ℤ := ∑ j ∈ (U.erase i).erase i', sgn T j * off P q Λ j (ω j)
  have hΛ' : (0 : ℤ) < Λ := by exact_mod_cast hΛ
  have hYU : ∀ y y' : Fin Λ, Y P q Λ T (Function.update (Function.update ω i y) i' y') U =
      sgn T i * ((y : ℕ) + 1 : ℤ) + sgn T i' * ((y' : ℕ) + 1 : ℤ) + rest := by
    intro y y'
    unfold Y
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ (mem_erase.2 ⟨hii.symm, hi'⟩), ← add_assoc]
    congr 1
    · congr 1
      · rw [Function.update_of_ne hii, Function.update_self]
        simp [off, hU hi]
      · rw [Function.update_self]
        simp [off, hU hi']
    · refine sum_congr rfl fun j hj => ?_
      obtain ⟨h1, h2⟩ := mem_erase.1 hj
      rw [Function.update_of_ne h1, Function.update_of_ne (mem_erase.1 h2).1]
  have hcard : ((U.erase i).erase i').card + 2 ≤ P.card := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hii.symm, hi'⟩), card_erase_of_mem hi]
    have h1 := card_le_card hU
    have h2 : 1 < U.card := one_lt_card.2 ⟨i, hi, i', hi', hii⟩
    omega
  have hrest : |rest| ≤ (P.card - 2 : ℤ) * Λ := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (Λ : ℤ) fun j hj => ?_).trans ?_)
    · have hjP : j ∈ P := hU (mem_of_mem_erase (mem_of_mem_erase hj))
      have := (ω j).2
      simp only [off, hjP, ite_true]
      rcases sgn_cases T j with h | h <;> rw [h] <;> simp only [one_mul, neg_mul, abs_neg] <;>
        rw [abs_of_nonneg (by positivity)] <;> exact_mod_cast this
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by omega) hΛ'.le
  let a₀ : ℤ := if sgn T i = 1 then -rest - Λ else -rest + 1
  have hsum : ∀ y' : Fin Λ, ∑ y : Fin Λ,
      (A P q Λ T (Function.update (Function.update ω i y) i' y')
        (-Y P q Λ T (Function.update (Function.update ω i y) i' y') U) : ℝ) =
      Win P q Λ T ω (a₀ - sgn T i' * ((y' : ℕ) + 1 : ℤ)) := by
    intro y'
    have h1 : ∀ y : Fin Λ, A P q Λ T (Function.update (Function.update ω i y) i' y')
        (-Y P q Λ T (Function.update (Function.update ω i y) i' y') U) =
        (Pᶜ.powerset.filter fun D => Y P q Λ T ω D =
          (-rest - sgn T i' * ((y' : ℕ) + 1 : ℤ)) - sgn T i * ((y : ℕ) + 1 : ℤ)).card := by
      intro y
      rw [A_congr (ω' := ω), hYU]
      · unfold A
        congr 1
        refine filter_congr fun D _ => ?_
        rw [show -(sgn T i * ((y : ℕ) + 1 : ℤ) + sgn T i' * ((y' : ℕ) + 1 : ℤ) + rest) =
          (-rest - sgn T i' * ((y' : ℕ) + 1 : ℤ)) - sgn T i * ((y : ℕ) + 1 : ℤ) by ring]
      · intro j hj
        rw [Function.update_of_ne, Function.update_of_ne]
        · rintro rfl; exact hj (hU hi)
        · rintro rfl; exact hj (hU hi')
    simp only [h1]
    rw [← Nat.cast_sum, sum_eq_window _ _ _ (sgn_cases T i)]
    unfold Win
    congr 3
    have : (if sgn T i = 1 then -rest - sgn T i' * ((y' : ℕ) + 1 : ℤ) - Λ else
        -rest - sgn T i' * ((y' : ℕ) + 1 : ℤ) + 1) = a₀ - sgn T i' * ((y' : ℕ) + 1 : ℤ) := by
      simp only [a₀]; split_ifs <;> ring
    rw [this]
  simp only [hsum]
  have hconst : (Λ : ℝ) * Pᶜ.card.choose (T ∩ Pᶜ).card =
      ∑ _y' : Fin Λ, (Pᶜ.card.choose (T ∩ Pᶜ).card : ℝ) := by simp
  rw [hconst, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ y' : Fin Λ, |a₀ - sgn T i' * ((y' : ℕ) + 1 : ℤ)| ≤ (P.card : ℕ) * (Λ : ℤ) := by
    intro y'
    have h1 := abs_le.1 hrest
    have h2 := y'.2
    have h3 : ((y' : ℕ) : ℤ) + 1 ≤ Λ := by exact_mod_cast h2
    have h4 : (0 : ℤ) ≤ (y' : ℕ) := by positivity
    simp only [a₀]
    rw [abs_le]
    rcases sgn_cases T i' with h | h <;> rw [h] <;> split_ifs <;> constructor <;> linarith
  refine (sum_le_sum fun y' _ => win_bound hq hΛ hw hD ω _ (hb y')).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_filter,
    sum_const, nsmul_eq_mul]
  refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) _
  exact_mod_cast card_bad hΛ (Pᶜ.card * q) a₀ (sgn_cases T i')

end GriffithsRestrictedSums
